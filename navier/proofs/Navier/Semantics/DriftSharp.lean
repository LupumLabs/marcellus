import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Navier.Semantics.DefiniteCertificate
import Navier.Semantics.DriftGalerkin

/-! A finite pencil and a tail row close the scalar drift relaxation on `[0, L]`.

For two real phases `f` on `[0, L]` and a continuous shear `γ`, the main form is
`β (f) = ∫ γ (f₁ F₀ - f₀ F₁)`, `F = ∫_0^x f`, the imaginary part of `∫ γ conj(f̂) F̂` for
`f̂ = f₀ - i f₁`. Rotating `F` by `ω = ∫_0^x γ / (2 λ)` gives `R` with
`λ |R'|² = λ |f|² + γ² |F|² / (4 λ) - γ (f₁ F₀ - f₀ F₁)` and `|F (x)|² = |R (x)|² ≤ x ‖R'‖²`,
so `|β (f)| ≤ λ ‖f‖²` whenever `∫ x γ² ≤ 4 λ²`: the paired constant `√(∫ x γ²) / 2`, half the
plain Cauchy-Schwarz constant and below the Hilbert-Schmidt one `√(∫ x γ² / 2)`.

If the Galerkin pencil `a G - b K ≤ λ M` holds on the hats (the conclusion of
`pencil_le_of_certificate`) and the tail row `a* c² < b`, `c² (k + a*)² ≤ (k - λ) (b - a* c²)`
holds with `a² ∫ x γ² ≤ 4 a*²` and `Δ² / 6 ≤ c²`, then `|a β (f)| ≤ b ‖f'‖² + k ‖f‖²` for every
two-phase `H¹` profile on `[0, L]`, with no boundary condition at either end: the interpolant
split of `DriftRelaxation` carries the finite part and the Schur complement the remainder. -/

namespace Navier.Semantics.DriftSharp

open MeasureTheory Set Finset Matrix Real
open DriftRelaxation DriftGalerkin DefiniteCertificate

set_option autoImplicit false

noncomputable section

/-! ### Forms on two phases -/

/-- Primitive from the surface `x = 0`. -/
def surfacePrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

/-- Shear pairing `∫_0^L γ (u₁ W₀ - u₀ W₁)` with `W = ∫_0^x w`. -/
def shearPair (γ : ℝ → ℝ) (L : ℝ) (u w : Fin 2 → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, γ x * (u 1 x * surfacePrimitive (w 0) x - u 0 x * surfacePrimitive (w 1) x)

/-- Squared norm of two phases on `[0, L]`. -/
def phaseNorm (L : ℝ) (u : Fin 2 → ℝ → ℝ) : ℝ := ∑ i, ∫ x in (0 : ℝ)..L, u i x ^ 2

/-- Inner product of two phases on `[0, L]`. -/
def phaseInner (L : ℝ) (u w : Fin 2 → ℝ → ℝ) : ℝ := ∑ i, ∫ x in (0 : ℝ)..L, u i x * w i x

/-- The two phases exchanged. -/
def phaseSwap (u : Fin 2 → ℝ → ℝ) : Fin 2 → ℝ → ℝ := ![u 1, u 0]

/-- `s u + t w`. -/
def combine (s t : ℝ) (u w : Fin 2 → ℝ → ℝ) : Fin 2 → ℝ → ℝ := fun i x => s * u i x + t * w i x

private theorem integrableOn {g : ℝ → ℝ} {L : ℝ} (hg : ContinuousOn g (Icc 0 L)) {a b : ℝ}
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) : IntervalIntegrable g volume a b := by
  exact (hg.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private theorem zero_mem {L : ℝ} (hL : 0 ≤ L) : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩

private theorem top_mem {L : ℝ} (hL : 0 ≤ L) : L ∈ Icc 0 L := ⟨hL, le_rfl⟩

private theorem continuousOn_primitive {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ContinuousOn g (Icc 0 L)) : ContinuousOn (surfacePrimitive g) (Icc 0 L) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (integrableOn hg (zero_mem hL)
    (top_mem hL)) (left_mem_uIcc (b := L))
  rwa [uIcc_of_le hL] at h

private theorem hasDerivAt_primitive {g : ℝ → ℝ} {L : ℝ} (hg : ContinuousOn g (Icc 0 L)) {x : ℝ}
    (hx : x ∈ Ioo 0 L) : HasDerivAt (surfacePrimitive g) (g x) x := by
  have hxm : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
  exact intervalIntegral.integral_hasDerivAt_right
    (integrableOn hg (zero_mem (hxm.1.trans hxm.2)) hxm)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))

private theorem primitive_zero (g : ℝ → ℝ) : surfacePrimitive g 0 = 0 := by
  simp [surfacePrimitive]

/-! ### The gauge bound -/

/-- **Paired shear bound.** For a continuous shear `γ` with `∫_0^L x γ² ≤ C ≤ 4 λ²` and two
continuous phases, `β (f) ≤ λ ‖f‖²`. The proof rotates the primitive by the gauge
`∫_0^x γ / (2 λ)` and uses `|R (x)|² ≤ x ‖R'‖²`; no sign or monotonicity of `γ` is used. -/
theorem shear_form_le {γ : ℝ → ℝ} {L lam C : ℝ} (hL : 0 ≤ L) (hγ : ContinuousOn γ (Icc 0 L))
    (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C) (hlam : 0 < lam) (hC4 : C ≤ 4 * lam ^ 2)
    {f : Fin 2 → ℝ → ℝ} (hf : ∀ i, ContinuousOn (f i) (Icc 0 L)) :
    shearPair γ L f f ≤ lam * phaseNorm L f := by
  set F0 := surfacePrimitive (f 0)
  set F1 := surfacePrimitive (f 1)
  set Γ := surfacePrimitive γ
  set ω : ℝ → ℝ := fun x => Γ x / (2 * lam) with hω
  have F0c := continuousOn_primitive hL (hf 0)
  have F1c := continuousOn_primitive hL (hf 1)
  have ωc : ContinuousOn ω (Icc 0 L) := (continuousOn_primitive hL hγ).div_const _
  set R0 : ℝ → ℝ := fun x => cos (ω x) * F0 x + sin (ω x) * F1 x with hR0
  set R1 : ℝ → ℝ := fun x => cos (ω x) * F1 x - sin (ω x) * F0 x with hR1
  set D0 : ℝ → ℝ := fun x => cos (ω x) * f 0 x + sin (ω x) * f 1 x + γ x / (2 * lam) * R1 x
    with hD0
  set D1 : ℝ → ℝ := fun x => cos (ω x) * f 1 x - sin (ω x) * f 0 x - γ x / (2 * lam) * R0 x
    with hD1
  have cosc : ContinuousOn (fun x => cos (ω x)) (Icc 0 L) :=
    Real.continuous_cos.comp_continuousOn ωc
  have sinc : ContinuousOn (fun x => sin (ω x)) (Icc 0 L) :=
    Real.continuous_sin.comp_continuousOn ωc
  have R0c : ContinuousOn R0 (Icc 0 L) := (cosc.mul F0c).add (sinc.mul F1c)
  have R1c : ContinuousOn R1 (Icc 0 L) := (cosc.mul F1c).sub (sinc.mul F0c)
  have D0c : ContinuousOn D0 (Icc 0 L) :=
    ((cosc.mul (hf 0)).add (sinc.mul (hf 1))).add ((hγ.div_const _).mul R1c)
  have D1c : ContinuousOn D1 (Icc 0 L) :=
    ((cosc.mul (hf 1)).sub (sinc.mul (hf 0))).sub ((hγ.div_const _).mul R0c)
  have derivs : ∀ x ∈ Ioo 0 L, HasDerivAt R0 (D0 x) x ∧ HasDerivAt R1 (D1 x) x := by
    intro x hx
    have dF0 := hasDerivAt_primitive (hf 0) hx
    have dF1 := hasDerivAt_primitive (hf 1) hx
    have dω : HasDerivAt ω (γ x / (2 * lam)) x := (hasDerivAt_primitive hγ hx).div_const _
    have dc := dω.cos
    have ds := dω.sin
    constructor
    · refine ((dc.mul dF0).add (ds.mul dF1)).congr_deriv ?_
      simp only [hD0, hR1]
      ring
    · refine ((dc.mul dF1).sub (ds.mul dF0)).congr_deriv ?_
      simp only [hD1, hR0]
      ring
  have zero0 : R0 0 = 0 := by simp [hR0, F0, F1, primitive_zero]
  have zero1 : R1 0 = 0 := by simp [hR1, F0, F1, primitive_zero]
  have rep : ∀ x ∈ Icc 0 L, R0 x = ∫ t in (0 : ℝ)..x, D0 t ∧ R1 x = ∫ t in (0 : ℝ)..x, D1 t := by
    intro x hx
    have sub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc le_rfl hx.2
    have dsub : ∀ y ∈ Ioo 0 x, y ∈ Ioo 0 L := fun y hy => ⟨hy.1, hy.2.trans_le hx.2⟩
    constructor
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (R0c.mono sub)
        (fun y hy => (derivs y (dsub y hy)).1) (integrableOn D0c (zero_mem hL) hx), zero0, sub_zero]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (R1c.mono sub)
        (fun y hy => (derivs y (dsub y hy)).2) (integrableOn D1c (zero_mem hL) hx), zero1, sub_zero]
  set W := (∫ t in (0 : ℝ)..L, D0 t ^ 2) + ∫ t in (0 : ℝ)..L, D1 t ^ 2 with hW
  have W0 : 0 ≤ W := add_nonneg (intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _)
    (intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _)
  have rotation : ∀ x, F0 x ^ 2 + F1 x ^ 2 = R0 x ^ 2 + R1 x ^ 2 := by
    intro x
    simp only [hR0, hR1]
    linear_combination (-(F0 x ^ 2 + F1 x ^ 2)) * Real.cos_sq_add_sin_sq (ω x)
  have prefix_le : ∀ {D : ℝ → ℝ}, ContinuousOn D (Icc 0 L) → ∀ x ∈ Icc 0 L,
      (∫ t in (0 : ℝ)..x, D t) ^ 2 ≤ x * ∫ t in (0 : ℝ)..L, D t ^ 2 := by
    intro D hD x hx
    have cs := integral_sq_le hx.1 (integrableOn hD (zero_mem hL) hx)
      (integrableOn (hD.pow 2) (zero_mem hL) hx)
    rw [sub_zero] at cs
    have mono : ∫ t in (0 : ℝ)..x, D t ^ 2 ≤ ∫ t in (0 : ℝ)..L, D t ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun t => sq_nonneg (D t))
        (integrableOn (hD.pow 2) (zero_mem hL) (top_mem hL))
    exact cs.trans (mul_le_mul_of_nonneg_left mono hx.1)
  have size : ∀ x ∈ Icc 0 L, F0 x ^ 2 + F1 x ^ 2 ≤ x * W := by
    intro x hx
    rw [rotation, (rep x hx).1, (rep x hx).2, hW, mul_add]
    exact add_le_add (prefix_le D0c x hx) (prefix_le D1c x hx)
  have identity : ∀ x, γ x * (f 1 x * F0 x - f 0 x * F1 x) =
      lam * (f 0 x ^ 2 + f 1 x ^ 2) + γ x ^ 2 * (F0 x ^ 2 + F1 x ^ 2) / (4 * lam) -
        lam * (D0 x ^ 2 + D1 x ^ 2) := by
    intro x
    have expand : D0 x ^ 2 + D1 x ^ 2 = (cos (ω x) ^ 2 + sin (ω x) ^ 2) *
        (f 0 x ^ 2 + f 1 x ^ 2 + (γ x / (2 * lam)) ^ 2 * (F0 x ^ 2 + F1 x ^ 2) +
          2 * (γ x / (2 * lam)) * (f 0 x * F1 x - f 1 x * F0 x)) := by
      simp only [hD0, hD1, hR0, hR1]
      ring
    rw [expand, Real.cos_sq_add_sin_sq, one_mul]
    field_simp
    ring
  have i := fun {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 L)) =>
    integrableOn hg (zero_mem hL) (top_mem hL)
  have f2 : ∀ k, ContinuousOn (fun x => f k x ^ 2) (Icc 0 L) := fun k => (hf k).pow 2
  have xγ : ContinuousOn (fun x => x * γ x ^ 2) (Icc 0 L) := continuousOn_id.mul (hγ.pow 2)
  have point : ∀ x ∈ Icc 0 L, γ x * (f 1 x * F0 x - f 0 x * F1 x) ≤
      lam * (f 0 x ^ 2 + f 1 x ^ 2) + W / (4 * lam) * (x * γ x ^ 2) -
        lam * (D0 x ^ 2 + D1 x ^ 2) := by
    intro x hx
    rw [identity x]
    have hs := mul_le_mul_of_nonneg_left (size x hx) (sq_nonneg (γ x))
    have h4 : 0 < 4 * lam := by positivity
    have : γ x ^ 2 * (F0 x ^ 2 + F1 x ^ 2) / (4 * lam) ≤ W / (4 * lam) * (x * γ x ^ 2) := by
      rw [div_le_iff₀ h4, div_mul_eq_mul_div, div_mul_cancel₀ _ h4.ne']
      nlinarith
    linarith
  have lhs : IntervalIntegrable (fun x => γ x * (f 1 x * F0 x - f 0 x * F1 x)) volume 0 L :=
    i (hγ.mul (((hf 1).mul F0c).sub ((hf 0).mul F1c)))
  have I1 := i (f2 0)
  have I2 := i (f2 1)
  have I3 := i xγ
  have I4 := i (D0c.pow 2)
  have I5 := i (D1c.pow 2)
  have bound := intervalIntegral.integral_mono_on hL lhs
    ((((I1.add I2).const_mul lam).add (I3.const_mul _)).sub ((I4.add I5).const_mul lam)) point
  rw [intervalIntegral.integral_sub (((I1.add I2).const_mul lam).add (I3.const_mul _))
      ((I4.add I5).const_mul lam),
    intervalIntegral.integral_add ((I1.add I2).const_mul lam) (I3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add I1 I2,
    intervalIntegral.integral_add I4 I5, ← hW] at bound
  have hC' : W / (4 * lam) * (∫ x in (0 : ℝ)..L, x * γ x ^ 2) ≤ lam * W := by
    have h4 : 0 < 4 * lam := by positivity
    calc W / (4 * lam) * (∫ x in (0 : ℝ)..L, x * γ x ^ 2) ≤ W / (4 * lam) * (4 * lam ^ 2) :=
          mul_le_mul_of_nonneg_left (hC.trans hC4) (div_nonneg W0 h4.le)
      _ = lam * W := by field_simp
  have norm : phaseNorm L f = (∫ x in (0 : ℝ)..L, f 0 x ^ 2) + ∫ x in (0 : ℝ)..L, f 1 x ^ 2 := by
    simp [phaseNorm, Fin.sum_univ_two]
  rw [shearPair, norm]
  linarith

/-! ### Swap and bilinear expansion -/

/-- Exchanging the phases reverses the shear form. -/
theorem shearPair_swap (γ : ℝ → ℝ) (L : ℝ) (u : Fin 2 → ℝ → ℝ) :
    shearPair γ L (phaseSwap u) (phaseSwap u) = -shearPair γ L u u := by
  simp only [shearPair, phaseSwap, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← intervalIntegral.integral_neg]
  congr 1
  funext x
  ring

/-- Exchanging the phases keeps the norm. -/
theorem phaseNorm_swap (L : ℝ) (u : Fin 2 → ℝ → ℝ) : phaseNorm L (phaseSwap u) = phaseNorm L u := by
  simp [phaseNorm, phaseSwap, Fin.sum_univ_two, add_comm]

/-- The squared norm is nonnegative. -/
theorem phaseNorm_nonneg {L : ℝ} (hL : 0 ≤ L) (u : Fin 2 → ℝ → ℝ) : 0 ≤ phaseNorm L u :=
  Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _

private theorem continuousOn_swap {L : ℝ} {u : Fin 2 → ℝ → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 L)) : ∀ i, ContinuousOn (phaseSwap u i) (Icc 0 L) := by
  intro i
  fin_cases i
  · exact hu 1
  · exact hu 0

private theorem continuousOn_combine {L : ℝ} {u w : Fin 2 → ℝ → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 L)) (hw : ∀ i, ContinuousOn (w i) (Icc 0 L)) (s t : ℝ) :
    ∀ i, ContinuousOn (combine s t u w i) (Icc 0 L) := fun i =>
  (continuousOn_const.mul (hu i)).add (continuousOn_const.mul (hw i))

private theorem primitive_combine {L : ℝ} (hL : 0 ≤ L) {u w : Fin 2 → ℝ → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 L)) (hw : ∀ i, ContinuousOn (w i) (Icc 0 L)) (s t : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 L) (i : Fin 2) :
    surfacePrimitive (combine s t u w i) x =
      s * surfacePrimitive (u i) x + t * surfacePrimitive (w i) x := by
  simp only [surfacePrimitive, combine]
  rw [intervalIntegral.integral_add ((integrableOn (hu i) (zero_mem hL) hx).const_mul s)
    ((integrableOn (hw i) (zero_mem hL) hx).const_mul t), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private theorem pair_integrable {γ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hγ : ContinuousOn γ (Icc 0 L))
    {u w : Fin 2 → ℝ → ℝ} (hu : ∀ i, ContinuousOn (u i) (Icc 0 L))
    (hw : ∀ i, ContinuousOn (w i) (Icc 0 L)) :
    IntervalIntegrable (fun x => γ x * (u 1 x * surfacePrimitive (w 0) x -
      u 0 x * surfacePrimitive (w 1) x)) volume 0 L :=
  integrableOn (hγ.mul (((hu 1).mul (continuousOn_primitive hL (hw 0))).sub
    ((hu 0).mul (continuousOn_primitive hL (hw 1))))) (zero_mem hL) (top_mem hL)

/-- Bilinear expansion of the shear form at `s u + t w`. -/
theorem shear_expand {γ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hγ : ContinuousOn γ (Icc 0 L))
    {u w : Fin 2 → ℝ → ℝ} (hu : ∀ i, ContinuousOn (u i) (Icc 0 L))
    (hw : ∀ i, ContinuousOn (w i) (Icc 0 L)) (s t : ℝ) :
    shearPair γ L (combine s t u w) (combine s t u w) = s ^ 2 * shearPair γ L u u +
      s * t * (shearPair γ L u w + shearPair γ L w u) + t ^ 2 * shearPair γ L w w := by
  have same : ∀ x ∈ uIcc 0 L, γ x * (combine s t u w 1 x * surfacePrimitive (combine s t u w 0) x -
      combine s t u w 0 x * surfacePrimitive (combine s t u w 1) x) =
      s ^ 2 * (γ x * (u 1 x * surfacePrimitive (u 0) x - u 0 x * surfacePrimitive (u 1) x)) +
      s * t * (γ x * (u 1 x * surfacePrimitive (w 0) x - u 0 x * surfacePrimitive (w 1) x) +
        γ x * (w 1 x * surfacePrimitive (u 0) x - w 0 x * surfacePrimitive (u 1) x)) +
      t ^ 2 * (γ x * (w 1 x * surfacePrimitive (w 0) x - w 0 x * surfacePrimitive (w 1) x)) := by
    intro x hx
    rw [uIcc_of_le hL] at hx
    rw [primitive_combine hL hu hw s t hx, primitive_combine hL hu hw s t hx]
    simp only [combine]
    ring
  have Iuu := pair_integrable hL hγ hu hu
  have Iuw := pair_integrable hL hγ hu hw
  have Iwu := pair_integrable hL hγ hw hu
  have Iww := pair_integrable hL hγ hw hw
  unfold shearPair
  rw [intervalIntegral.integral_congr same,
    intervalIntegral.integral_add ((Iuu.const_mul _).add ((Iuw.add Iwu).const_mul _))
      (Iww.const_mul _),
    intervalIntegral.integral_add (Iuu.const_mul _) ((Iuw.add Iwu).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add Iuw Iwu]

/-- Expansion of the squared norm at `s u + t w`. -/
theorem phaseNorm_expand {L : ℝ} (hL : 0 ≤ L) {u w : Fin 2 → ℝ → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 L)) (hw : ∀ i, ContinuousOn (w i) (Icc 0 L)) (s t : ℝ) :
    phaseNorm L (combine s t u w) =
      s ^ 2 * phaseNorm L u + 2 * s * t * phaseInner L u w + t ^ 2 * phaseNorm L w := by
  have one : ∀ i, ∫ x in (0 : ℝ)..L, combine s t u w i x ^ 2 =
      s ^ 2 * (∫ x in (0 : ℝ)..L, u i x ^ 2) + 2 * s * t * (∫ x in (0 : ℝ)..L, u i x * w i x) +
        t ^ 2 * ∫ x in (0 : ℝ)..L, w i x ^ 2 := by
    intro i
    have Iu := integrableOn ((hu i).pow 2) (zero_mem hL) (top_mem hL)
    have Iuw := integrableOn (show ContinuousOn (fun x => u i x * w i x) (Icc 0 L) from
      (hu i).mul (hw i)) (zero_mem hL) (top_mem hL)
    have Iw := integrableOn ((hw i).pow 2) (zero_mem hL) (top_mem hL)
    have expand : (fun x => combine s t u w i x ^ 2) = fun x =>
        s ^ 2 * u i x ^ 2 + 2 * s * t * (u i x * w i x) + t ^ 2 * w i x ^ 2 := by
      funext x; simp only [combine]; ring
    rw [expand, intervalIntegral.integral_add ((Iu.const_mul _).add (Iuw.const_mul _))
      (Iw.const_mul _), intervalIntegral.integral_add (Iu.const_mul _) (Iuw.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp only [phaseNorm, phaseInner, one, Fin.sum_univ_two]
  ring

/-- Cauchy-Schwarz for two phases. -/
theorem phaseInner_sq_le {L : ℝ} (hL : 0 ≤ L) {u w : Fin 2 → ℝ → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 L)) (hw : ∀ i, ContinuousOn (w i) (Icc 0 L)) :
    phaseInner L u w ^ 2 ≤ phaseNorm L u * phaseNorm L w := by
  have polynomial : ∀ s : ℝ,
      0 ≤ phaseNorm L u * (s * s) + 2 * phaseInner L u w * s + phaseNorm L w := by
    intro s
    have h := phaseNorm_nonneg hL (combine s 1 u w)
    rw [phaseNorm_expand hL hu hw] at h
    nlinarith
  have d := discrim_le_zero polynomial
  dsimp [discrim] at d
  nlinarith

/-- **Shear bound with a coefficient.** If `a² C ≤ 4 a*²`, `0 < a*`, then
`|a β (f)| ≤ a* ‖f‖²` on continuous phases. -/
theorem shear_abs_le {γ : ℝ → ℝ} {L a astar C : ℝ} (hL : 0 ≤ L) (hγ : ContinuousOn γ (Icc 0 L))
    (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C) (hstar : 0 < astar)
    (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) {f : Fin 2 → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 L)) :
    |a * shearPair γ L f f| ≤ astar * phaseNorm L f := by
  by_cases ha : a = 0
  · simp only [ha, zero_mul, abs_zero]
    exact mul_nonneg hstar.le (phaseNorm_nonneg hL f)
  have hpos : 0 < |a| := abs_pos.mpr ha
  set lam := astar / |a| with hlam
  have lam0 : 0 < lam := div_pos hstar hpos
  have hC4 : C ≤ 4 * lam ^ 2 := by
    rw [hlam, div_pow, sq_abs, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith [mul_comm C (a ^ 2)]
  have up := shear_form_le hL hγ hC lam0 hC4 hf
  have down := shear_form_le hL hγ hC lam0 hC4 (continuousOn_swap hf)
  rw [shearPair_swap, phaseNorm_swap] at down
  have bound : |shearPair γ L f f| ≤ lam * phaseNorm L f := abs_le.mpr ⟨by linarith, up⟩
  rw [abs_mul]
  calc |a| * |shearPair γ L f f| ≤ |a| * (lam * phaseNorm L f) :=
        mul_le_mul_of_nonneg_left bound hpos.le
    _ = astar * phaseNorm L f := by rw [hlam]; field_simp

/-- **Polarized shear bound.** `(a (β (u, w) + β (w, u)))² ≤ 4 a*² ‖u‖² ‖w‖²`. -/
theorem shear_cross_sq_le {γ : ℝ → ℝ} {L a astar C : ℝ} (hL : 0 ≤ L)
    (hγ : ContinuousOn γ (Icc 0 L)) (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C) (hstar : 0 < astar)
    (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) {u w : Fin 2 → ℝ → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 L)) (hw : ∀ i, ContinuousOn (w i) (Icc 0 L)) :
    (a * (shearPair γ L u w + shearPair γ L w u)) ^ 2 ≤
      4 * astar ^ 2 * (phaseNorm L u * phaseNorm L w) := by
  set S := shearPair γ L u w + shearPair γ L w u
  have polynomial : ∀ s : ℝ, 0 ≤ astar * phaseNorm L u * (s * s) + (-(a * S)) * s +
      astar * phaseNorm L w := by
    intro s
    have plus := shear_abs_le hL hγ hC hstar hnorm (continuousOn_combine hu hw s 1)
    have minus := shear_abs_le hL hγ hC hstar hnorm (continuousOn_combine hu hw s (-1))
    rw [shear_expand hL hγ hu hw, phaseNorm_expand hL hu hw] at plus minus
    have p := (abs_le.mp plus).2
    have m := (abs_le.mp minus).1
    nlinarith
  have d := discrim_le_zero polynomial
  dsimp [discrim] at d
  nlinarith

/-! ### Profiles, rows and the relaxation -/

/-- A two-phase `H¹` profile on `[0, L]`: each value is its value at `0` plus the integral of
an integrable, square integrable slope. No endpoint value is prescribed. -/
structure LayerProfile (L : ℝ) where
  value : Fin 2 → ℝ → ℝ
  slope : Fin 2 → ℝ → ℝ
  primitive : ∀ i, ∀ x ∈ Icc 0 L, value i x = value i 0 + ∫ t in (0 : ℝ)..x, slope i t
  slope_integrable : ∀ i, IntervalIntegrable (slope i) volume 0 L
  slope_sq_integrable : ∀ i, IntervalIntegrable (fun t => slope i t ^ 2) volume 0 L

namespace LayerProfile

variable {L : ℝ}

/-- Profile values are continuous on `[0, L]`. -/
theorem continuousOn (f : LayerProfile L) (hL : 0 ≤ L) (i : Fin 2) :
    ContinuousOn (f.value i) (Icc 0 L) := by
  have prim := intervalIntegral.continuousOn_primitive_interval' (f.slope_integrable i)
    (left_mem_uIcc (b := L))
  rw [uIcc_of_le hL] at prim
  exact (continuousOn_const.add prim).congr fun x hx => f.primitive i x hx

/-- The phases exchanged. -/
def swap (f : LayerProfile L) : LayerProfile L where
  value := phaseSwap f.value
  slope := phaseSwap f.slope
  primitive := by
    intro i
    fin_cases i
    · exact f.primitive 1
    · exact f.primitive 0
  slope_integrable := by
    intro i
    fin_cases i
    · exact f.slope_integrable 1
    · exact f.slope_integrable 0
  slope_sq_integrable := by
    intro i
    fin_cases i
    · exact f.slope_sq_integrable 1
    · exact f.slope_sq_integrable 0

end LayerProfile

/-- The finite pencil inequality on the hats, `re (c* (a G - b K) c) ≤ λ re (c* M c)`: the
conclusion of `pencil_le_of_certificate` with `B = a G - b K`. -/
def PencilBound (γ : ℝ → ℝ) (N : ℕ) (L a b lam : ℝ) : Prop :=
  ∀ c : Fin (N + 1) → ℂ,
    (star c ⬝ᵥ (((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L) *ᵥ c)).re ≤
      lam * (star c ⬝ᵥ (massMatrix N L *ᵥ c)).re

/-- The tail row of one cell, report TAIL after the similarity scaling: `b = d / t`, `a*` bounds
`a ‖A₀‖`, `c²` bounds the element constant `Δ² / 6`. -/
structure TailRow (lam k astar b c2 : ℝ) : Prop where
  gap : astar * c2 < b
  schur : c2 * (k + astar) ^ 2 ≤ (k - lam) * (b - astar * c2)

/-- An accepted certificate of `λ M + b K + i a (H - Hᵀ) / 2` gives the pencil bound. -/
theorem pencilBound_of_certificate {γ : ℝ → ℝ} {N : ℕ} {L a b lam : ℝ} (cert : Certificate)
    (hbox : cert.Encloses ((lam : ℂ) • massMatrix N L -
      ((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L)))
    (hcheck : cert.Checks (N + 1)) : PencilBound γ N L a b lam := fun c =>
  cert.pencil_le_of_certificate _ _ (massMatrix_isHermitian N L)
    (((shearMatrix_isHermitian γ N L).smul (Complex.conj_ofReal a)).sub
      ((stiffnessMatrix_isHermitian N L).smul (Complex.conj_ofReal b))) lam hbox hcheck c

private theorem pencil_re {γ : ℝ → ℝ} {N : ℕ} {L a b : ℝ} (u₀ u₁ : ℕ → ℝ) :
    (star (phasor N u₀ u₁) ⬝ᵥ (((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L) *ᵥ
      phasor N u₀ u₁)).re =
      a * shearSum γ N L u₀ u₁ - b * (stiffnessForm N L u₀ + stiffnessForm N L u₁) := by
  rw [sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    Complex.sub_re, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    shearMatrix_re, stiffnessMatrix_re]

/-- At the constant nodal vector the shear and stiffness forms vanish and the mass form is
`2 L`, so the pencil bound forces `0 ≤ λ`. -/
theorem PencilBound.lam_nonneg {γ : ℝ → ℝ} {N : ℕ} {L a b lam : ℝ}
    (finite : PencilBound γ N L a b lam) (hN : 0 < N) (hL : 0 < L) : 0 ≤ lam := by
  have h := finite (phasor N (fun _ => 1) (fun _ => 1))
  rw [pencil_re, massMatrix_re, massForm_const hN] at h
  have z1 : shearSum γ N L (fun _ => 1) (fun _ => 1) = 0 := by simp [shearSum]
  have z2 : stiffnessForm N L (fun _ => (1 : ℝ)) = 0 := by simp [stiffnessForm]
  rw [z1, z2] at h
  nlinarith

/-- The tail row puts the cell rate above the finite top. -/
theorem TailRow.lam_le {lam k astar b c2 : ℝ} (tail : TailRow lam k astar b c2) (hc2 : 0 ≤ c2) :
    lam ≤ k := by
  have β0 : 0 < b - astar * c2 := sub_pos.mpr tail.gap
  have : 0 ≤ (k - lam) * (b - astar * c2) := le_trans (by positivity) tail.schur
  nlinarith [(mul_nonneg_iff_of_pos_right β0).mp this]

/-- Completing the square of the tail row. -/
theorem tail_close {lam k astar b c2 X Z D : ℝ} (tail : TailRow lam k astar b c2) (hc2 : 0 < c2)
    (hstar : 0 ≤ astar) (hZD : Z ^ 2 ≤ c2 * D) :
    0 ≤ (k - lam) * X ^ 2 + b * D - 2 * (k + astar) * X * Z - astar * Z ^ 2 := by
  have β0 : 0 < b - astar * c2 := sub_pos.mpr tail.gap
  have b0 : 0 < b := lt_of_le_of_lt (mul_nonneg hstar hc2.le) tail.gap
  have schur := tail.schur
  have bD : b * Z ^ 2 ≤ b * (c2 * D) := mul_le_mul_of_nonneg_left hZD b0.le
  have key : 0 ≤ (b - astar * c2) * (c2 * ((k - lam) * X ^ 2 + b * D - 2 * (k + astar) * X * Z -
      astar * Z ^ 2)) := by
    nlinarith [sq_nonneg ((b - astar * c2) * Z - c2 * (k + astar) * X),
      mul_nonneg (mul_nonneg hc2.le (sq_nonneg X)) (sub_nonneg.mpr schur),
      mul_le_mul_of_nonneg_left bD β0.le]
  have pos : 0 < (b - astar * c2) * c2 := mul_pos β0 hc2
  nlinarith

private theorem relaxation_upper {N : ℕ} {L a b lam k astar c2 C : ℝ} {γ : ℝ → ℝ}
    (hN : 0 < N) (hL : 0 < L) (hγ : ContinuousOn γ (Icc 0 L))
    (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C) (hstar : 0 < astar)
    (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hc2 : width N L ^ 2 / 6 ≤ c2)
    (finite : PencilBound γ N L a b lam) (tail : TailRow lam k astar b c2) (f : LayerProfile L) :
    a * shearPair γ L f.value f.value ≤ b * phaseNorm L f.slope + k * phaseNorm L f.value := by
  have hL0 := hL.le
  set u : Fin 2 → ℕ → ℝ := fun i => nodal N L (f.value i) with hu
  set v : Fin 2 → ℝ → ℝ := fun i => interpolant N L (u i) with hv
  set e : Fin 2 → ℝ → ℝ := fun i x => f.value i x - v i x with he
  have vc : ∀ i, ContinuousOn (v i) (Icc 0 L) := fun i =>
    (continuous_interpolant N L _).continuousOn
  have ec : ∀ i, ContinuousOn (e i) (Icc 0 L) := fun i => (f.continuousOn hL0 i).sub (vc i)
  have split := fun i => fe_interpolant_split hN hL (f.primitive i) (f.slope_integrable i)
    (f.slope_sq_integrable i)
  set D := slopeDefect N L (f.value 0) (f.slope 0) + slopeDefect N L (f.value 1) (f.slope 1) with hD
  have hslope : phaseNorm L f.slope = stiffnessForm N L (u 0) + stiffnessForm N L (u 1) + D := by
    simp only [phaseNorm, Fin.sum_univ_two, (split 0).1, (split 1).1, hD, hu]
    ring
  have hD0 : 0 ≤ D := add_nonneg (split 0).2.1 (split 1).2.1
  have hc2' : 0 < c2 := lt_of_lt_of_le (by have := width_pos hN hL; positivity) hc2
  have hen : phaseNorm L e ≤ c2 * D := by
    have one : ∀ i, ∫ x in (0 : ℝ)..L, e i x ^ 2 ≤ c2 * slopeDefect N L (f.value i) (f.slope i) :=
      fun i => (split i).2.2.trans (mul_le_mul_of_nonneg_right hc2 (split i).2.1)
    simp only [phaseNorm, Fin.sum_univ_two, hD, mul_add]
    exact add_le_add (one 0) (one 1)
  have hvn : phaseNorm L v = massForm N L (u 0) + massForm N L (u 1) := by
    simp only [phaseNorm, Fin.sum_univ_two, hv, mass_interpolant hN hL]
  have hβv : shearPair γ L v v = shearSum γ N L (u 0) (u 1) := by
    rw [← shear_interpolant N (integrableOn hγ (zero_mem hL0) (top_mem hL0))]
    rfl
  have fin := finite (phasor N (u 0) (u 1))
  rw [pencil_re, massMatrix_re] at fin
  have k0 : 0 ≤ k := (finite.lam_nonneg hN hL).trans (tail.lam_le hc2'.le)
  have hf : f.value = combine 1 1 v e := by
    funext i x
    simp [combine, he]
  have hβ : shearPair γ L f.value f.value =
      shearPair γ L v v + (shearPair γ L v e + shearPair γ L e v) + shearPair γ L e e := by
    rw [hf, shear_expand hL0 hγ vc ec]
    ring
  have hn : phaseNorm L f.value = phaseNorm L v + 2 * phaseInner L v e + phaseNorm L e := by
    rw [hf, phaseNorm_expand hL0 vc ec]
    ring
  have bee := shear_abs_le hL0 hγ hC hstar hnorm ec
  have bve := shear_cross_sq_le hL0 hγ hC hstar hnorm vc ec
  have cs := phaseInner_sq_le hL0 vc ec
  set X := Real.sqrt (phaseNorm L v) with hX
  set Z := Real.sqrt (phaseNorm L e) with hZ
  have X2 : X ^ 2 = phaseNorm L v := Real.sq_sqrt (phaseNorm_nonneg hL0 v)
  have Z2 : Z ^ 2 = phaseNorm L e := Real.sq_sqrt (phaseNorm_nonneg hL0 e)
  have X0 : 0 ≤ X := Real.sqrt_nonneg _
  have Z0 : 0 ≤ Z := Real.sqrt_nonneg _
  have cross : |a * (shearPair γ L v e + shearPair γ L e v)| ≤ 2 * astar * X * Z := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc _ ≤ 4 * astar ^ 2 * (phaseNorm L v * phaseNorm L e) := bve
      _ = (2 * astar * X * Z) ^ 2 := by rw [← X2, ← Z2]; ring
  have inner : |phaseInner L v e| ≤ X * Z := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc _ ≤ phaseNorm L v * phaseNorm L e := cs
      _ = (X * Z) ^ 2 := by rw [← X2, ← Z2]; ring
  have kinner : -(k * (X * Z)) ≤ k * phaseInner L v e := by
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le inner) k0
    linarith
  have closing := tail_close (X := X) tail hc2' hstar.le (Z2.symm ▸ hen : Z ^ 2 ≤ c2 * D)
  rw [X2, Z2] at closing
  have ee := (abs_le.mp bee).2
  have ve := (abs_le.mp cross).2
  rw [← hvn, ← hβv] at fin
  rw [hβ, hn, hslope]
  linarith [mul_nonneg k0 (phaseNorm_nonneg hL0 e)]

/-- **Scalar relaxation from the finite pencil and the tail row.** On `[0, L]` with `N`
elements, a continuous shear `γ` with `∫_0^L x γ² ≤ C`, the pencil bound
`a G - b K ≤ λ M` on the hats and the tail row with `a² C ≤ 4 a*²` and `Δ² / 6 ≤ c²` give
`|a β (f)| ≤ b ‖f'‖² + k ‖f‖²` for every two-phase `H¹` profile on `[0, L]`. -/
theorem scalar_relaxation_of_fe {N : ℕ} {L a b lam k astar c2 C : ℝ} {γ : ℝ → ℝ}
    (hN : 0 < N) (hL : 0 < L) (hγ : ContinuousOn γ (Icc 0 L))
    (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C) (hstar : 0 < astar)
    (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hc2 : width N L ^ 2 / 6 ≤ c2)
    (finite : PencilBound γ N L a b lam) (tail : TailRow lam k astar b c2) (f : LayerProfile L) :
    |a * shearPair γ L f.value f.value| ≤ b * phaseNorm L f.slope + k * phaseNorm L f.value := by
  have up := relaxation_upper hN hL hγ hC hstar hnorm hc2 finite tail f
  have down := relaxation_upper hN hL hγ hC hstar hnorm hc2 finite tail f.swap
  change a * shearPair γ L (phaseSwap f.value) (phaseSwap f.value) ≤
    b * phaseNorm L (phaseSwap f.slope) + k * phaseNorm L (phaseSwap f.value) at down
  rw [shearPair_swap, phaseNorm_swap, phaseNorm_swap] at down
  exact abs_le.mpr ⟨by linarith, up⟩

/-- The relaxation with the finite pencil discharged by an accepted kernel certificate of
`λ M + b K + i a (H - Hᵀ) / 2`. -/
theorem scalar_relaxation_of_certificate {N : ℕ} {L a b lam k astar c2 C : ℝ} {γ : ℝ → ℝ}
    (hN : 0 < N) (hL : 0 < L) (hγ : ContinuousOn γ (Icc 0 L))
    (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C) (hstar : 0 < astar)
    (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hc2 : width N L ^ 2 / 6 ≤ c2) (cert : Certificate)
    (hbox : cert.Encloses ((lam : ℂ) • massMatrix N L -
      ((a : ℂ) • shearMatrix γ N L - (b : ℂ) • stiffnessMatrix N L)))
    (hcheck : cert.Checks (N + 1)) (tail : TailRow lam k astar b c2) (f : LayerProfile L) :
    |a * shearPair γ L f.value f.value| ≤ b * phaseNorm L f.slope + k * phaseNorm L f.value :=
  scalar_relaxation_of_fe hN hL hγ hC hstar hnorm hc2
    (pencilBound_of_certificate cert hbox hcheck) tail f

end

end Navier.Semantics.DriftSharp
