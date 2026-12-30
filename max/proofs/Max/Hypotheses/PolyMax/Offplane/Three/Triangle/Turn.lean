import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Rim
import Max.Hypotheses.PolyMax.Offplane.Three.Phase

/-! # The triangle of three like charges: turns of the normalised charges along the frontier

Three sites s of space. Write p for their copy in the complex plane (`Disc.copy`), z for the
point of p with parameters x, Pᵢ = z − pᵢ, rᵢ = |Pᵢ|, λ for the weights, Ξ = `Disc.map p x`
and X ψ for the frontier curve `Disc.curve p (1/3) ψ`. For real charges e,
`Triangle.field s e x` is the field G = Σ eᵢ Pᵢ / rᵢ³. With G the field at X ψ,
`Triangle.tilt s e ψ` is Re(conj G · i e^{iψ/2}) and `Triangle.cotilt s e ψ` is
Re(conj G · e^{iψ/2}).

In all results below the sites are not on one line.

* `Triangle.field_ne`: at a parameter with positive weights the field of charges of sum 0,
  not all 0, is not 0.
* `Triangle.field_differentiableAt`: the field of any charges is differentiable at each
  parameter with positive weights. `Triangle.field_continuousOn`: it is continuous on the set
  of these parameters.
* `Triangle.field_of_turn`: let x be on the frontier of the region, let the derivative of the
  normalised charges at x kill a, and let its image be orthogonal to a vector n. Then
  Re(conj G δ) = 0, with δ the displacement along a (`Triangle.shift`) and G the field at x
  of the charges (n.2 − n.1, −n.2, n.1).
* `Triangle.tilt_differentiable`: the tilt of any charges is differentiable.
* `Triangle.turns_of_cross`: suppose that for all charges e of sum 0, not all 0, and every
  zero ψ of the tilt of e, the derivative of the tilt at ψ times the cotilt at ψ is negative.
  Then for each vector n ≠ 0 at most one ψ of [0, 2π) has the image of the derivative of the
  normalised charges at X ψ orthogonal to n. This is the hypothesis `turns` of
  `Triangle.sheet_of_rim`.

Proofs. `field_ne`: if Σ (eᵢ/rᵢ³) Pᵢ = 0 then eᵢ/rᵢ³ = c λᵢ for one real c
(`Triangle.relation`), so eᵢ = c mᵢ with mᵢ = λᵢ rᵢ³. Summing, c Σ mᵢ = 0, so c = 0 and e = 0.

`field_of_turn`: x has positive weights, and near x the normalised charges are (m₁/S, m₂/S)
with S = Σ mᵢ (`Triangle.normal_near`). Let Mᵢ be the derivative of mᵢ at x. By the quotient
rule, S² times the product of n with the derivative along v is Σ Eᵢ Mᵢ v, with
E = S (0, n.1, n.2) − (n.1 m₁ + n.2 m₂) (1, 1, 1). Put kᵢ = Re(δ conj Pᵢ) / rᵢ³ and
e = (n.2 − n.1, −n.2, n.1); the claim is e · k = 0. Now E · m = 0, e · E = 0 and E · M v = 0
for every v. Also m · k = Re(δ conj Σ λᵢ Pᵢ) = 0, and M v · k = Re(δ conj ((δ_v + 3Ξ conj δ_v)/2))
with δ_v the displacement along v, which is 0 by `Triangle.kernel_form`. Take v with derivative
along v not 0 (`Triangle.fderiv_ne_zero`). The entries of S² times that derivative are
differences of entries of the cross product c of m and M v, so c ≠ 0, and the vectors of ℝ³
orthogonal to m and M v are the multiples of c. If E = 0 then n = 0 and e = 0. Otherwise E is
a nonzero multiple of c, so e · c = 0, and k is a multiple of c, so e · k = 0.

`turns_of_cross`: put e = (n.2 − n.1, −n.2, n.1); it has sum 0 and is not 0. The kernel at
X ψ (`Triangle.kernel`) has displacement i e^{iψ/2}, so by `field_of_turn` the tilt vanishes at
each ψ of the set. On the closed disc of radius 1/3, w ↦ G(Ξ⁻¹ w) is continuous and nowhere 0
(`field_ne`, `Disc.inverse_continuousOn`), so it has a continuous logarithm L (`Phase.log`).
With R = exp (Re L) and E ψ = ψ/2 − Im L, both at e^{iψ}/3, the tilt is −R sin E and the
cotilt is R cos E, E is continuous and E (ψ + 2π) = E ψ + π. By the hypothesis and `Phase.up`,
E crosses each multiple of π upwards, so by `Phase.count` it meets the multiples of π at most
once in [0, 2π). The tilt vanishes exactly where E is a multiple of π.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Filter Topology ComplexConjugate
open scoped Real

set_option autoImplicit false
noncomputable section

/-- The field Σ eᵢ Pᵢ / rᵢ³ of charges e at the point of the copy with parameters x. -/
def field (s : Fin 3 → Space) (e : Fin 3 → ℝ) (x : ℝ × ℝ) : ℂ :=
  ∑ i, (e i : ℂ) * (Disc.point (Disc.copy s) x - Disc.copy s i) /
    ((‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 3 : ℝ) : ℂ)

/-- Re(conj G · i e^{iψ/2}), G the field of e at the point of parameter ψ of the frontier
curve. -/
def tilt (s : Fin 3 → Space) (e : Fin 3 → ℝ) (ψ : ℝ) : ℝ :=
  (conj (field s e (Disc.curve (Disc.copy s) (1 / 3) ψ)) *
    (Complex.I * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I))).re

/-- Re(conj G · e^{iψ/2}). -/
def cotilt (s : Fin 3 → Space) (e : Fin 3 → ℝ) (ψ : ℝ) : ℝ :=
  (conj (field s e (Disc.curve (Disc.copy s) (1 / 3) ψ)) *
    Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I)).re

section Vectors

/-- The cross product of two vectors of ℝ³. -/
private def wedge (m w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![m 1 * w 2 - m 2 * w 1, m 2 * w 0 - m 0 * w 2, m 0 * w 1 - m 1 * w 0]

/-- A vector y of ℝ³ orthogonal to m and to w is a multiple of their cross product c:
|c|² y = (y · c) c. -/
private theorem par {m w y : Fin 3 → ℝ} (hm : ∑ i, y i * m i = 0) (hw : ∑ i, y i * w i = 0)
    (i : Fin 3) : (∑ j, wedge m w j ^ 2) * y i = (∑ j, y j * wedge m w j) * wedge m w i := by
  have c0 : wedge m w 0 = m 1 * w 2 - m 2 * w 1 := rfl
  have c1 : wedge m w 1 = m 2 * w 0 - m 0 * w 2 := rfl
  have c2 : wedge m w 2 = m 0 * w 1 - m 1 * w 0 := rfl
  simp only [Fin.sum_univ_three] at hm hw ⊢
  rw [c0,c1,c2]
  fin_cases i
  · show _ * y 0 = _ * wedge m w 0
    rw [c0]
    linear_combination
      ((m 2 * w 0 - m 0 * w 2) * m 2 - (m 0 * w 1 - m 1 * w 0) * m 1) * hw -
        ((m 2 * w 0 - m 0 * w 2) * w 2 - (m 0 * w 1 - m 1 * w 0) * w 1) * hm
  · show _ * y 1 = _ * wedge m w 1
    rw [c1]
    linear_combination
      ((m 0 * w 1 - m 1 * w 0) * m 0 - (m 1 * w 2 - m 2 * w 1) * m 2) * hw -
        ((m 0 * w 1 - m 1 * w 0) * w 0 - (m 1 * w 2 - m 2 * w 1) * w 2) * hm
  · show _ * y 2 = _ * wedge m w 2
    rw [c2]
    linear_combination
      ((m 1 * w 2 - m 2 * w 1) * m 1 - (m 2 * w 0 - m 0 * w 2) * m 0) * hw -
        ((m 1 * w 2 - m 2 * w 1) * w 1 - (m 2 * w 0 - m 0 * w 2) * w 0) * hm

/-- In ℝ³, let the cross product of m and w not vanish, and let E ≠ 0 and k both be orthogonal
to m and to w. Then a vector orthogonal to E is orthogonal to k. -/
private theorem orth {m w E k e : Fin 3 → ℝ} (c0 : wedge m w ≠ 0) (E0 : E ≠ 0)
    (Em : ∑ i, E i * m i = 0) (Ew : ∑ i, E i * w i = 0) (km : ∑ i, m i * k i = 0)
    (kw : ∑ i, w i * k i = 0) (eE : ∑ i, e i * E i = 0) : ∑ i, e i * k i = 0 := by
  set c := wedge m w
  have N : 0 < ∑ j, c j ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) fun h => c0 ?_
    funext j
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (c j)).mp h.symm j
        (Finset.mem_univ j))
  have hE := par Em Ew
  have hk := par (y := k) (m := m) (w := w)
    (by rw [← km]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
    (by rw [← kw]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have Ec : ∑ j, E j * c j ≠ 0 := by
    intro h
    apply E0
    funext i
    have k := hE i
    rw [h,zero_mul] at k
    exact (mul_eq_zero.mp k).resolve_left N.ne'
  have ec : ∑ j, e j * c j = 0 := by
    have h : (∑ j, c j ^ 2) * ∑ i, e i * E i = (∑ j, E j * c j) * ∑ i, e i * c i := by
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm,hE i]
      ring
    rw [eE,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left Ec
  have h : (∑ j, c j ^ 2) * ∑ i, e i * k i = (∑ j, k j * c j) * ∑ i, e i * c i := by
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,hk i]
    ring
  rw [ec,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left N.ne'

end Vectors

section Plane

variable {p : Fin 3 → ℂ} {x : ℝ × ℝ}

/-- The point minus a site is p₀ − pᵢ plus the displacement. -/
private theorem sub_disp (p : Fin 3 → ℂ) (i : Fin 3) :
    (fun w => Disc.point p w - p i) = fun w => p 0 - p i + disp p w := by
  funext w
  simp [Disc.point,disp_apply,weights,Disc.rate,Fin.sum_univ_three]
  ring

/-- If the point is not site i then, with P = z − pᵢ and δ the displacement along a,
(ℓᵢ |P|² + 3 λᵢ Re(δ conj P)) / conj P is ℓᵢ P + 3/2 λᵢ (δ + (P / conj P) conj δ). -/
private theorem part {i : Fin 3} (hP : Disc.point p x ≠ p i) (a : ℝ × ℝ) :
    ((Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
      3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re : ℝ) : ℂ) /
        conj (Disc.point p x - p i) =
      (Disc.rate a i : ℂ) * (Disc.point p x - p i) + 3 / 2 * (weights x i : ℂ) *
        (disp p a + (Disc.point p x - p i) / conj (Disc.point p x - p i) * conj (disp p a)) := by
  have hc : conj (Disc.point p x - p i) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hP)
  have hc' : Disc.point p x - p i ≠ 0 := sub_ne_zero.mpr hP
  push_cast
  rw [Complex.re_eq_add_conj,← Complex.mul_conj']
  simp only [map_mul,Complex.conj_conj]
  field_simp

/-- For sites not on one line and positive weights,
Σ (ℓᵢ rᵢ² + 3 λᵢ Re(δ conj Pᵢ)) / conj Pᵢ = (δ + 3Ξ conj δ)/2, with δ the displacement along a. -/
private theorem whole (line : Disc.area p ≠ 0) (hx : x ∈ Disc.inside) (a : ℝ × ℝ) :
    ∑ i, ((Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
      3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re : ℝ) : ℂ) /
        conj (Disc.point p x - p i) =
      (disp p a + 3 * Disc.map p x * conj (disp p a)) / 2 := by
  simp only [part (Disc.away line hx _)]
  have hl : ∑ i, (Disc.rate a i : ℂ) * (Disc.point p x - p i) = -disp p a := by
    rw [disp_apply]
    simp [Disc.rate,Fin.sum_univ_three]
    ring
  have hw : ∑ i, (weights x i : ℂ) = 1 := by
    rw [← Complex.ofReal_sum,weights_sum,Complex.ofReal_one]
  simp only [Fin.sum_univ_three,Disc.map] at hl hw ⊢
  linear_combination hl + 3 / 2 * disp p a * hw

/-- For sites not on one line and positive weights, let Mᵢ a = rᵢ (ℓᵢ rᵢ² + 3 λᵢ Re(δ_a conj Pᵢ))
for all i and a, with ℓ = `Disc.rate a` and δ_a the displacement along a. Then for every
complex δ and every v, Σ (Mᵢ v) Re(δ conj Pᵢ) / rᵢ³ = Re(δ conj ((δ_v + 3Ξ conj δ_v)/2)). -/
private theorem pair (line : Disc.area p ≠ 0) (hx : x ∈ Disc.inside)
    {M : Fin 3 → ℝ × ℝ →L[ℝ] ℝ}
    (hM : ∀ i a, M i a = ‖Disc.point p x - p i‖ * (Disc.rate a i * ‖Disc.point p x - p i‖ ^ 2 +
      3 * weights x i * (disp p a * conj (Disc.point p x - p i)).re)) (δ : ℂ) (v : ℝ × ℝ) :
    ∑ i, M i v * ((δ * conj (Disc.point p x - p i)).re / ‖Disc.point p x - p i‖ ^ 3) =
      (δ * conj ((disp p v + 3 * Disc.map p x * conj (disp p v)) / 2)).re := by
  rw [← whole line hx v,map_sum,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hP : Disc.point p x - p i ≠ 0 := sub_ne_zero.mpr (Disc.away line hx i)
  have r0 : ‖Disc.point p x - p i‖ ≠ 0 := norm_ne_zero_iff.mpr hP
  rw [hM]
  generalize Disc.rate v i * ‖Disc.point p x - p i‖ ^ 2 +
    3 * weights x i * (disp p v * conj (Disc.point p x - p i)).re = V
  generalize Disc.point p x - p i = P at hP r0 ⊢
  have hPP : P * conj P = ((‖P‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  have cP : conj P ≠ 0 := (map_ne_zero _).mpr hP
  have e : δ * conj ((V : ℂ) / conj P) = (V : ℂ) * (δ * conj P) / ((‖P‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_div₀,Complex.conj_ofReal,Complex.conj_conj,← hPP]
    field_simp
  rw [e,Complex.div_ofReal_re,Complex.re_ofReal_mul]
  field_simp

/-- For sites not on one line and positive weights, Σ λᵢ rᵢ³ Re(δ conj Pᵢ) / rᵢ³ = 0 for every
complex δ, as the point is the barycentre. -/
private theorem pair_cube (line : Disc.area p ≠ 0) (hx : x ∈ Disc.inside) (δ : ℂ) :
    ∑ i, cube p i x * ((δ * conj (Disc.point p x - p i)).re / ‖Disc.point p x - p i‖ ^ 3) =
      0 := by
  have e (i : Fin 3) : cube p i x * ((δ * conj (Disc.point p x - p i)).re /
      ‖Disc.point p x - p i‖ ^ 3) = (δ * conj ((weights x i : ℂ) * (Disc.point p x - p i))).re := by
    have r0 : ‖Disc.point p x - p i‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Disc.away line hx i))
    rw [map_mul,Complex.conj_ofReal,mul_left_comm,Complex.re_ofReal_mul,cube]
    field_simp
  simp only [e,← Complex.re_sum,← Finset.mul_sum,← map_sum,Disc.point_sub,map_zero,mul_zero,
    Complex.zero_re]

/-- The quotient rule: if each mᵢ has the derivative Mᵢ at x, S = Σ mᵢ is not 0 at x and F is
(m₁/S, m₂/S) near x, then the derivative of F at x along v is
((M₁ v S − m₁ Σ Mᵢ v) / S², (M₂ v S − m₂ Σ Mᵢ v) / S²). -/
private theorem quot {F : ℝ × ℝ → ℝ × ℝ} {m : Fin 3 → ℝ × ℝ → ℝ} {M : Fin 3 → ℝ × ℝ →L[ℝ] ℝ}
    (hm : ∀ i, HasFDerivAt (m i) (M i) x) (hS : ∑ i, m i x ≠ 0)
    (hF : F =ᶠ[𝓝 x] fun w => (m 1 w / ∑ i, m i w, m 2 w / ∑ i, m i w)) (v : ℝ × ℝ) :
    fderiv ℝ F x v = ((M 1 v * ∑ i, m i x - m 1 x * ∑ i, M i v) / (∑ i, m i x) ^ 2,
      (M 2 v * ∑ i, m i x - m 2 x * ∑ i, M i v) / (∑ i, m i x) ^ 2) := by
  have hσ : HasFDerivAt (fun w => ∑ i, m i w) (∑ i, M i) x :=
    HasFDerivAt.fun_sum fun i _ => hm i
  have hinv := (hasFDerivAt_inv hS).comp x hσ
  have hn (k : Fin 3) := (hm k).fun_mul hinv
  have e : (fun w => (m 1 w / ∑ i, m i w, m 2 w / ∑ i, m i w)) = fun w =>
      (m 1 w * ((fun x => x⁻¹) ∘ fun w => ∑ i, m i w) w,
        m 2 w * ((fun x => x⁻¹) ∘ fun w => ∑ i, m i w) w) := by
    funext w
    simp [div_eq_mul_inv]
  rw [hF.fderiv_eq,e,((hn 1).prodMk (hn 2)).fderiv]
  have hs : (∑ i, M i) v = ∑ i, M i v := sum_apply _ _ _
  simp only [ContinuousLinearMap.prod_apply,add_apply,
    smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,Function.comp_apply,smul_eq_mul,hs]
  generalize ∑ i, m i x = S at hS ⊢
  generalize ∑ i, M i v = T
  ext <;> field_simp <;> ring

end Plane

section Sites

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- Re(conj G δ) = Σ eᵢ Re(δ conj Pᵢ) / rᵢ³, with G the field of the charges e. -/
private theorem re_field (s : Fin 3 → Space) (e : Fin 3 → ℝ) (x : ℝ × ℝ) (δ : ℂ) :
    (conj (field s e x) * δ).re = ∑ i, e i *
      ((δ * conj (Disc.point (Disc.copy s) x - Disc.copy s i)).re /
        ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 3) := by
  rw [field,map_sum,Finset.sum_mul,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  rw [show ∀ a b c d : ℂ, a * b / c * d = a * (d * b) / c from fun a b c d => by ring]
  rw [Complex.div_ofReal_re,Complex.re_ofReal_mul,mul_div_assoc]

/-- For sites not on one line, a parameter with positive weights and charges e of sum 0 that
are not all 0, the field is not 0. -/
theorem field_ne (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) {e : Fin 3 → ℝ}
    (sum : ∑ i, e i = 0) (he : e ≠ 0) : field s e x ≠ 0 := by
  intro h
  have ar := Disc.area_copy line
  have r0 (i : Fin 3) : ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Disc.away ar hx i))
  have hw : ∑ i, ((e i / ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 3 : ℝ) : ℂ) *
      (Disc.point (Disc.copy s) x - Disc.copy s i) = 0 := by
    rw [← h,field]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have rel := relation ar hw
  set c := ∑ j, e j / ‖Disc.point (Disc.copy s) x - Disc.copy s j‖ ^ 3
  have ec (i : Fin 3) : e i = c * cube (Disc.copy s) i x := by
    have k := rel i
    rw [div_eq_iff (pow_ne_zero 3 (r0 i))] at k
    rw [cube,k]
    ring
  have hc : c * ∑ i, cube (Disc.copy s) i x = 0 := by
    rw [Finset.mul_sum,← sum]
    exact Finset.sum_congr rfl fun i _ => (ec i).symm
  have c0 : c = 0 := (mul_eq_zero.mp hc).resolve_right (cube_pos line hx).ne'
  exact he (funext fun i => by rw [ec i,c0,zero_mul,Pi.zero_apply])

/-- For sites not on one line the field is differentiable at each parameter with positive
weights. -/
theorem field_differentiableAt (line : ¬Collinear ℝ (Set.range s)) (e : Fin 3 → ℝ)
    (hx : x ∈ Disc.inside) : DifferentiableAt ℝ (field s e) x := by
  have ar := Disc.area_copy line
  have d (i : Fin 3) :
      DifferentiableAt ℝ (fun w => Disc.point (Disc.copy s) w - Disc.copy s i) x := by
    rw [sub_disp]
    exact (disp (Disc.copy s)).differentiableAt.const_add _
  have ne (i : Fin 3) : Disc.point (Disc.copy s) x - Disc.copy s i ≠ 0 :=
    sub_ne_zero.mpr (Disc.away ar hx i)
  have e' : field s e = fun w => ∑ i, (e i : ℂ) * (Disc.point (Disc.copy s) w - Disc.copy s i) *
      (((‖Disc.point (Disc.copy s) w - Disc.copy s i‖ ^ 3 : ℝ) : ℂ))⁻¹ := by
    funext w
    simp only [field,div_eq_mul_inv]
  rw [e']
  refine DifferentiableAt.fun_sum fun i _ => ((differentiableAt_const _).mul (d i)).mul ?_
  refine DifferentiableAt.fun_inv ?_ ?_
  · exact Complex.ofRealCLM.differentiableAt.comp x (((d i).norm ℝ (ne i)).pow 3)
  · exact_mod_cast pow_ne_zero 3 (norm_ne_zero_iff.mpr (ne i))

/-- For sites not on one line the field is continuous on the parameters with positive
weights. -/
theorem field_continuousOn (line : ¬Collinear ℝ (Set.range s)) (e : Fin 3 → ℝ) :
    ContinuousOn (field s e) Disc.inside := fun _ hx =>
  (field_differentiableAt line e hx).continuousAt.continuousWithinAt

/-- For sites not on one line and x on the frontier of the region, let the derivative at x of
the normalised charges kill a, and let its image be orthogonal to n. Then Re(conj G δ) = 0, with
δ the displacement along a and G the field of the charges (n.2 − n.1, −n.2, n.1). -/
theorem field_of_turn (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ frontier (region s))
    {a : ℝ × ℝ} (ka : fderiv ℝ (normal s) x a = 0) {n : ℝ × ℝ}
    (hn : ∀ v, Line.dot n (fderiv ℝ (normal s) x v) = 0) :
    (conj (field s ![n.2 - n.1, -n.2, n.1] x) * shift s a).re = 0 := by
  have ar := Disc.area_copy line
  have hin : x ∈ Disc.inside := by
    rw [Disc.region_frontier line] at hx
    exact hx.1
  choose M hM hMa using fun i => cube_hasFDerivAt (p := Disc.copy s) x i
  have S0 := (cube_pos line hin).ne'
  have D := quot hM S0 (normal_near line hin)
  obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ (normal s) x v ≠ 0 := by
    by_contra h
    push Not at h
    exact fderiv_ne_zero line hx (ContinuousLinearMap.ext h)
  have kw := pair ar hin hMa (shift s a) v
  have kf := (kernel_form line hin a).mp ka v
  have km := pair_cube ar hin (shift s a)
  rw [re_field]
  obtain ⟨k,hk⟩ : ∃ k : Fin 3 → ℝ, ∀ i, k i =
      (shift s a * conj (Disc.point (Disc.copy s) x - Disc.copy s i)).re /
        ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 3 := ⟨_,fun i => rfl⟩
  simp only [← hk] at kw km ⊢
  rw [shift_eq v] at kf
  have kw' : ∑ i, M i v * k i = 0 := by
    rw [kw]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.div_re,
      Complex.div_im,Complex.add_re,Complex.add_im] at kf ⊢
    norm_num at kf ⊢
    linarith
  obtain ⟨m,hm⟩ : ∃ m : Fin 3 → ℝ, ∀ i, m i = cube (Disc.copy s) i x := ⟨_,fun i => rfl⟩
  simp only [← hm] at D km S0
  have Dv := D v
  simp only [Fin.sum_univ_three] at Dv S0
  obtain ⟨E,hE⟩ : ∃ E : Fin 3 → ℝ, E = ![-(n.1 * m 1 + n.2 * m 2),
      n.1 * (m 0 + m 1 + m 2) - (n.1 * m 1 + n.2 * m 2),
      n.2 * (m 0 + m 1 + m 2) - (n.1 * m 1 + n.2 * m 2)] := ⟨_,rfl⟩
  have e0 : E 0 = -(n.1 * m 1 + n.2 * m 2) := by rw [hE]; rfl
  have e1 : E 1 = n.1 * (m 0 + m 1 + m 2) - (n.1 * m 1 + n.2 * m 2) := by rw [hE]; rfl
  have e2 : E 2 = n.2 * (m 0 + m 1 + m 2) - (n.1 * m 1 + n.2 * m 2) := by rw [hE]; rfl
  have Em : ∑ i, E i * m i = 0 := by
    rw [Fin.sum_univ_three,e0,e1,e2]
    ring
  have Ew : ∑ i, E i * M i v = 0 := by
    have h := hn v
    rw [Dv] at h
    simp only [Line.dot] at h
    rw [Fin.sum_univ_three,e0,e1,e2]
    field_simp at h
    linear_combination h
  have eE : ∑ i, (![n.2 - n.1, -n.2, n.1] : Fin 3 → ℝ) i * E i = 0 := by
    rw [Fin.sum_univ_three,e0,e1,e2]
    show (n.2 - n.1) * _ + -n.2 * _ + n.1 * _ = 0
    ring
  have c0 : wedge m (fun i => M i v) ≠ 0 := by
    intro h
    have h0 : m 1 * M 2 v - m 2 * M 1 v = 0 := congrFun h 0
    have h1 : m 2 * M 0 v - m 0 * M 2 v = 0 := congrFun h 1
    have h2 : m 0 * M 1 v - m 1 * M 0 v = 0 := congrFun h 2
    apply hv
    rw [Dv]
    refine Prod.ext (div_eq_zero_iff.mpr (Or.inl ?_)) (div_eq_zero_iff.mpr (Or.inl ?_))
    · linear_combination h2 - h0
    · linear_combination h0 - h1
  by_cases E0 : E = 0
  · have h0 := e0
    have h1 := e1
    have h2 := e2
    rw [E0,Pi.zero_apply] at h0 h1 h2
    have n1 : n.1 = 0 :=
      (mul_eq_zero.mp (by linarith : n.1 * (m 0 + m 1 + m 2) = 0)).resolve_right S0
    have n2 : n.2 = 0 :=
      (mul_eq_zero.mp (by linarith : n.2 * (m 0 + m 1 + m 2) = 0)).resolve_right S0
    rw [Fin.sum_univ_three]
    show (n.2 - n.1) * _ + -n.2 * _ + n.1 * _ = 0
    rw [n1,n2]
    ring
  · exact orth c0 E0 Em Ew km kw' eE

/-- For sites not on one line the tilt of the field of any charges is differentiable. -/
theorem tilt_differentiable (line : ¬Collinear ℝ (Set.range s)) (e : Fin 3 → ℝ) :
    Differentiable ℝ (tilt s e) := by
  intro ψ
  have hc : DifferentiableAt ℝ (Disc.curve (Disc.copy s) (1 / 3)) ψ :=
    (Disc.curve_hasDerivAt (Disc.area_copy line) (by norm_num) (by norm_num) ψ).differentiableAt
  have hG : DifferentiableAt ℝ (fun t => field s e (Disc.curve (Disc.copy s) (1 / 3) t)) ψ :=
    (field_differentiableAt line e (curve_inside line ψ)).comp ψ hc
  have hC : DifferentiableAt ℝ
      (fun t => conj (field s e (Disc.curve (Disc.copy s) (1 / 3) t))) ψ :=
    Complex.conjCLE.differentiableAt.comp ψ hG
  have hX : DifferentiableAt ℝ
      (fun t : ℝ => Complex.I * Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)) ψ :=
    ((((hasDerivAt_id ψ).div_const 2).ofReal_comp.mul_const Complex.I).cexp.const_mul
      Complex.I).differentiableAt
  exact Complex.reCLM.differentiableAt.comp ψ (hC.mul hX)

/-- For sites not on one line and charges e of sum 0, not all 0, there are R > 0 and a
continuous E with E (ψ + 2π) = E ψ + π, tilt = −R sin E and cotilt = R cos E. -/
private theorem polar (line : ¬Collinear ℝ (Set.range s)) {e : Fin 3 → ℝ}
    (sum : ∑ i, e i = 0) (he : e ≠ 0) :
    ∃ R E : ℝ → ℝ, Continuous E ∧ (∀ ψ, E (ψ + 2 * π) = E ψ + ((1 : ℕ) : ℝ) * π) ∧
      (∀ ψ, 0 < R ψ) ∧ (∀ ψ, tilt s e ψ = -(R ψ * Real.sin (E ψ))) ∧
        ∀ ψ, cotilt s e ψ = R ψ * Real.cos (E ψ) := by
  have ar := Disc.area_copy line
  have Kb : Metric.closedBall (0 : ℂ) (1 / 3) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have c3 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 3) :=
    Metric.mem_closedBall_self (by norm_num)
  obtain ⟨L,Lc,hL⟩ := Phase.log (isCompact_closedBall (0 : ℂ) (1 / 3))
    ((convex_closedBall (0 : ℂ) (1 / 3)).starConvex c3) c3
    (g := fun w => field s e (Function.invFunOn (Disc.map (Disc.copy s)) Disc.inside w))
    ((field_continuousOn line e).comp ((Disc.inverse_continuousOn ar).mono Kb)
      fun w hw => Disc.inverse_mem ar (Kb hw))
    fun w hw => field_ne line (Disc.inverse_mem ar (Kb hw)) sum he
  set q : ℝ → ℂ := fun ψ => ((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I) with hq
  have qK (ψ : ℝ) : q ψ ∈ Metric.closedBall (0 : ℂ) (1 / 3) := by
    rw [mem_closedBall_zero_iff,hq,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
      Complex.norm_of_nonneg (by norm_num)]
  have qc : Continuous q :=
    continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
  have qp (ψ : ℝ) : q (ψ + 2 * π) = q ψ := by
    have e : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    simp only [hq,Complex.ofReal_add,add_mul,Complex.exp_add,e,mul_one]
  have hG (ψ : ℝ) : field s e (Disc.curve (Disc.copy s) (1 / 3) ψ) = Complex.exp (L (q ψ)) :=
    (hL _ (qK ψ)).symm
  refine ⟨fun ψ => Real.exp (L (q ψ)).re,fun ψ => ψ / 2 - (L (q ψ)).im,?_,fun ψ => ?_,
    fun ψ => Real.exp_pos _,fun ψ => ?_,fun ψ => ?_⟩
  · exact (continuous_id.div_const 2).sub (Complex.continuous_im.comp (Lc.comp_continuous qc qK))
  · beta_reduce
    rw [qp]
    push_cast
    ring
  · beta_reduce
    rw [tilt,hG]
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
    rw [Real.sin_sub]
    ring
  · beta_reduce
    rw [cotilt,hG]
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
    rw [Real.cos_sub]
    ring

/-- For sites not on one line, suppose that for all charges e of sum 0, not all 0, and every
zero ψ of the tilt of e, the derivative of the tilt at ψ times the cotilt at ψ is negative.
Then for each vector n ≠ 0 at most one parameter of [0, 2π) has the image of the derivative
of the normalised charges at the frontier curve orthogonal to n. -/
theorem turns_of_cross (line : ¬Collinear ℝ (Set.range s))
    (cross : ∀ e : Fin 3 → ℝ, ∑ i, e i = 0 → e ≠ 0 → ∀ ψ, tilt s e ψ = 0 →
      deriv (tilt s e) ψ * cotilt s e ψ < 0)
    {n : ℝ × ℝ} (hn : n ≠ 0) :
    {ψ | ψ ∈ Set.Ico 0 (2 * π) ∧ ∀ v, Line.dot n
      (fderiv ℝ (normal s) (Disc.curve (Disc.copy s) (1 / 3) ψ) v) = 0}.Subsingleton := by
  set e : Fin 3 → ℝ := ![n.2 - n.1, -n.2, n.1]
  have sum : ∑ i, e i = 0 := by
    rw [Fin.sum_univ_three]
    show n.2 - n.1 + -n.2 + n.1 = 0
    ring
  have he : e ≠ 0 := by
    intro h
    have h1 : -n.2 = 0 := congrFun h 1
    have h2 : n.1 = 0 := congrFun h 2
    exact hn (Prod.ext h2 (neg_eq_zero.mp h1))
  obtain ⟨R,E,Ec,step,pos,ht,hc⟩ := polar line sum he
  have up (ψ : ℝ) (k : ℤ) (hk : E ψ = k * π) :
      (∀ᶠ t in 𝓝[>] ψ, k * π < E t) ∧ ∀ᶠ t in 𝓝[<] ψ, E t < k * π := by
    have t0 : tilt s e ψ = 0 := by rw [ht,hk,Real.sin_int_mul_pi,mul_zero,neg_zero]
    have cr := cross e sum he ψ t0
    rw [hc] at cr
    refine Phase.up Ec.continuousAt hk (tilt_differentiable line e ψ).hasDerivAt
      (Eventually.of_forall pos) (Eventually.of_forall ht) ?_
    have := pos ψ
    by_contra h
    push Not at h
    nlinarith
  have cnt := Phase.count Ec step up 0
  rw [zero_add,Nat.cast_one] at cnt
  refine Set.encard_le_one_iff_subsingleton.mp ((Set.encard_le_encard ?_).trans cnt)
  rintro ψ ⟨hψ,hv⟩
  refine ⟨hψ,?_⟩
  have f := field_of_turn line (curve_frontier line ψ) (kernel_ker line ψ) hv
  rw [shift_kernel line] at f
  have t0 : tilt s e ψ = 0 := f
  rw [ht] at t0
  have s0 : Real.sin (E ψ) = 0 := by
    have := pos ψ
    rcases mul_eq_zero.mp (neg_eq_zero.mp t0) with h | h
    · linarith
    · exact h
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp s0
  exact ⟨k,hk.symm⟩

end Sites

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
